import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.RelativeNerveLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveReflection

/-!
# Extending sections along inner anodyne maps

The relative nerve of a diagram of quasicategories is an inner fibration over the nerve of the
base, so sections extend along inner anodyne subcomplexes of nerves, in particular over chains
which pair by reflection.

## Main results

* `Canon.RelativeNerve.innerFibrations_mapNat`
* `Canon.NerveSection.exists_extension_innerAnodyne`
* `Canon.NerveSection.exists_extension_reflection`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- A map of diagrams which is an inner fibration at every object gives an inner fibration of
relative nerves. -/
theorem RelativeNerve.innerFibrations_mapNat (α : F ⟶ G)
    (hα : ∀ c, SSet.innerFibrations (α.app c)) : SSet.innerFibrations (mapNat α) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine hasLiftingProperty_mapNat α (fun j h ↦ ?_)
    fun c ↦ hα c _ (SSet.horn_ι_mem_innerHornInclusions h0 hn)
  rename_i n
  rcases (h.symm ▸ Set.mem_univ (Fin.last (n + 2)) :
    Fin.last (n + 2) ∈ Set.range (initialSegment j.castSucc).toOrderHom ∪ {i}) with ⟨a, ha⟩ | ha
  · have := congrArg Fin.val ha
    have h' : (a : ℕ) < (j : ℕ) + 1 := a.2
    change (a : ℕ) = n + 2 at this
    omega
  · exact hn.ne ha.symm

namespace NerveSection

variable {D : Type} [SmallCategory D] {p : nerve D ⟶ nerve I}

/-- A section of a diagram of quasicategories extends along an inner anodyne inclusion of
subcomplexes of a nerve. -/
theorem exists_extension_innerAnodyne (hF : ∀ i, SSet.Quasicategory (F.obj i))
    {S T : (nerve D).Subcomplex} (hST : S ≤ T)
    (hS : SSet.innerAnodyneExtensions
      ((NerveExtension.smallCopy.{u} S).preimage (NerveExtension.smallCopy.{u} T).ι).ι)
    (s : NerveSection (S.ι ≫ p) F) :
    ∃ t : NerveSection (T.ι ≫ p) F,
      ∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m), t.app ⟨x.1, hST m x.2⟩ = s.app x := by
  let G : I ⥤ SSet.{u} := (Functor.const I).obj
    ((Functor.const SimplexCategoryᵒᵖ).obj (PUnit.{u + 1} : Type u))
  let α : F ⟶ G := { app := fun c ↦ { app := fun m ↦ ↾fun _ ↦ PUnit.unit } }
  let t₀ : NerveSection (T.ι ≫ p) G := { app := fun _ ↦ PUnit.unit, compat := fun _ _ ↦ rfl }
  have hα : ∀ c, SSet.innerFibrations (α.app c) := fun c ↦ by
    have hT : Limits.IsTerminal (G.obj c) :=
      Limits.IsTerminal.ofUniqueHom (fun Y ↦ { app := fun m ↦ ↾fun _ ↦ PUnit.unit }) fun _ _ ↦ rfl
    exact ((SSet.quasicategory_iff_of_isTerminal (α.app c) hT).1 (hF c)).mem
  let σ := RelativeNerve.sectionEquiv s
  let τ := RelativeNerve.sectionEquiv t₀
  let A := (NerveExtension.smallCopy.{u} S).preimage (NerveExtension.smallCopy.{u} T).ι
  let f : (A : SSet.{u}) ⟶ relativeNerve F :=
    { app := fun m ↦ ↾fun x ↦ σ.1.app m ⟨⟨_, x.2⟩⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply σ.1 g ⟨⟨_, x.2⟩⟩ }
  let b : (NerveExtension.smallCopy.{u} T : SSet.{u}) ⟶ relativeNerve G :=
    { app := fun m ↦ ↾fun x ↦ τ.1.app m ⟨⟨_, x.2⟩⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply τ.1 g ⟨⟨_, x.2⟩⟩ }
  have := hS _ (RelativeNerve.innerFibrations_mapNat α hα)
  have sq : CommSq f A.ι (RelativeNerve.mapNat α) b :=
    ⟨NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      RelativeNerve.Simplex.ext (σ.2 m ⟨⟨_, x.2⟩⟩) (Function.hfunext rfl fun j k hjk ↦ by
        cases eq_of_heq hjk
        exact Subsingleton.helim (α := PUnit) (β := PUnit) rfl _ _))⟩
  let up : ∀ {m : SimplexCategoryᵒᵖ}, (nerve D).obj m → (nerve (AsSmall.{u} D)).obj m :=
    fun {m} x ↦ (show ComposableArrows D m.unop.len from x) ⋙ AsSmall.up
  let L : SSet.uliftFunctor.{u, 0}.obj (T : SSet.{0}) ⟶ relativeNerve F :=
    { app := fun m ↦ ↾fun x ↦ sq.lift.app m ⟨up x.down.1, x.down.2⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply sq.lift g
          (⟨up x.down.1, x.down.2⟩ : (NerveExtension.smallCopy.{u} T : SSet.{u}).obj m) }
  have hL : ∀ m x, (L.app m x).base = chain (T.ι ≫ p) x.down := fun m x ↦ congrArg
      RelativeNerve.Simplex.base
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) ⟨up x.down.1, x.down.2⟩)
  refine ⟨RelativeNerve.sectionEquiv.symm ⟨L, hL⟩, fun {m} x ↦ ?_⟩
  have e : L.app m ⟨⟨x.1, hST m x.2⟩⟩ = σ.1.app m ⟨x⟩ := ConcreteCategory.congr_hom
    (NatTrans.congr_app sq.fac_left m) (⟨⟨up x.1, hST m x.2⟩, x.2⟩ : (A : SSet.{u}).obj m)
  exact (RelativeNerve.lastValue_congr e _ (Functor.congr_obj (σ.2 m ⟨x⟩) _)).trans
    (congrArg (fun t : NerveSection (S.ι ≫ p) F ↦ t.app x)
      (RelativeNerve.sectionEquiv.symm_apply_apply s))

/-- Reflections into marked objects of a category give ones in its small copy. -/
theorem data_smallCopy {P : D → Prop} {r : D → Arrow D} {S T : (nerve D).Subcomplex}
    (hD : NerveReflection.Data P r S T) :
    NerveReflection.Data (C := AsSmall.{u} D) (fun z ↦ P (AsSmall.down.obj z))
      (fun y ↦ AsSmall.up.mapArrow.obj (r (AsSmall.down.obj y)))
      (NerveExtension.smallCopy S) (NerveExtension.smallCopy T) := by
  have hnd : ∀ {k : ℕ} {x : (nerve (AsSmall.{u} D)) _⦋k⦌},
      x ∈ (nerve (AsSmall.{u} D)).nonDegenerate k →
      (NerveExtension.down x : (nerve D) _⦋k⦌) ∈ (nerve D).nonDegenerate k := fun {k x} hx ↦ by
    exact (NerveChain.mem_nonDegenerate_iff (x := NerveExtension.down x)).2 fun i e ↦
      NerveChain.mem_nonDegenerate_iff.1 hx i (congrArg AsSmall.up.mapArrow.obj e)
  have hins : ∀ {k : ℕ} {x : ComposableArrows (AsSmall.{u} D) (k + 1)} {p : Fin k},
      NerveReflection.IsInserted (fun z ↦ P (AsSmall.down.obj z))
        (fun y ↦ AsSmall.up.mapArrow.obj (r (AsSmall.down.obj y))) x p →
      NerveReflection.IsInserted P r (NerveExtension.down x) p := fun h ↦
    ⟨h.entry, congrArg AsSmall.down.mapArrow.obj h.step⟩
  exact
  { mem_of_hom := fun f h ↦ hD.mem_of_hom f.down h
    exists_reflection := fun {y z} hy hz f ↦ by
      obtain ⟨L, η, hη, e⟩ := hD.exists_reflection hy hz f.down
      refine ⟨⟨L⟩, ⟨η⟩, ⟨hη.1, fun w hw ↦ ?_⟩, congrArg AsSmall.up.mapArrow.obj e⟩
      obtain ⟨hinj, hsurj⟩ := hη.2 (AsSmall.down.obj w) hw
      exact ⟨fun g g' h ↦ ULift.down_injective (hinj (congrArg ULift.down h)),
        fun a ↦ (hsurj a.down).elim fun g hg ↦ ⟨⟨g⟩, congrArg ULift.up hg⟩⟩
    exists_entry := fun k x hx hxT hxS ↦ hD.exists_entry k _ (hnd hx) hxT hxS
    entry_lt := fun k x p hx hxT hxS hp e ↦ hD.entry_lt k _ p (hnd hx) hxT hxS hp
      (congrArg AsSmall.down.mapArrow.obj e)
    omit_notMem := fun k x p hx hxT hxS hi ↦ hD.omit_notMem k _ p (hnd hx) hxT hxS (hins hi)
    insert_mem := fun k x p hx hi hxT hxS ↦ hD.insert_mem k _ p (hnd hx) (hins hi) hxT hxS }

/-- A section of a diagram of quasicategories extends over chains which pair by reflection. -/
theorem exists_extension_reflection (hF : ∀ i, SSet.Quasicategory (F.obj i)) {P : D → Prop}
    {r : D → Arrow D} {S T : (nerve D).Subcomplex} (hD : NerveReflection.Data P r S T)
    (hST : S ≤ T) (s : NerveSection (S.ι ≫ p) F) :
    ∃ t : NerveSection (T.ι ≫ p) F,
      ∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m), t.app ⟨x.1, hST m x.2⟩ = s.app x :=
  exists_extension_innerAnodyne hF hST
    (NerveReflection.innerAnodyneExtensions_ι (data_smallCopy hD)) s

end NerveSection

end Canon
