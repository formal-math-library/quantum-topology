import Canon.Other.Proofs.Lemmas.Category.Center.FactorizableRetract
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Centralizer

/-!
# The centre of the ind-completion of a non-degenerate braided fusion category

For the ind-completion of a braided fusion category in characteristic zero whose only compact
transparent objects are sums of units, morphisms of the centre between products of compact objects
crossed by the braiding and by the inverse braiding are sums of products, every object of the
centre on a compact object is a direct summand of a sum of such products, and some object with a
compact carrier pairs compact objects with transformations to the identity functor.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w u

attribute [local instance] Cardinal.fact_isRegular_aleph0 Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{w} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsIndFusionCategory k C]

namespace IsIndFusionCategory

open DrinfeldCenter

variable (C) in
/-- The property of being compact, whose full subcategory is the fusion category. -/
private abbrev compact : ObjectProperty C :=
  isCardinalPresentable C Cardinal.aleph0.{w}

variable (C) in
/-- The category of compact objects. -/
private abbrev CompactObj : Type u :=
  (compact C).FullSubcategory

/-- The restriction to the compact objects of an object of the centre with a compact carrier. -/
noncomputable def restrictCompact [(compact C).IsMonoidal]
    (Z : DrinfeldCenter C) (hZ : IsFinitelyPresentable.{w} Z.1) :
    DrinfeldCenter (CompactObj C) :=
  ⟨⟨Z.1, hZ⟩,
    { β := fun U => (compact C).isoMk (Z.2.β U.obj)
      monoidal := fun U V => ObjectProperty.hom_ext _ (Z.2.monoidal U.obj V.obj)
      naturality := fun f => ObjectProperty.hom_ext _ (Z.2.naturality f.hom) }⟩

omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] in
include k in
/-- A morphism between carriers of objects of the centre that commutes with the crossings past
compact objects commutes with all crossings. -/
theorem comm_of_compact {X Y : DrinfeldCenter C} (f : X.1 ⟶ Y.1)
    (h : ∀ U, IsFinitelyPresentable.{w} U → f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f)
    (U : C) : f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f := by
  have := IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k) X.1
  let η : tensorLeft X.1 ⟶ tensorRight Y.1 :=
    { app := fun U => f ▷ U ≫ (Y.2.β U).hom
      naturality := fun U V g => by
        change X.1 ◁ g ≫ f ▷ V ≫ (Y.2.β V).hom = (f ▷ U ≫ (Y.2.β U).hom) ≫ g ▷ Y.1
        rw [whisker_exchange_assoc, Y.2.naturality, Category.assoc] }
  let η' : tensorLeft X.1 ⟶ tensorRight Y.1 :=
    { app := fun U => (X.2.β U).hom ≫ U ◁ f
      naturality := fun U V g => by
        change X.1 ◁ g ≫ (X.2.β V).hom ≫ V ◁ f = ((X.2.β U).hom ≫ U ◁ f) ≫ g ▷ Y.1
        rw [← Category.assoc, X.2.naturality, Category.assoc, Category.assoc, whisker_exchange] }
  exact congrArg (fun e : tensorLeft X.1 ⟶ tensorRight Y.1 => e.app U)
    (IsIndFiniteSemisimple.natTrans_ext_compact k (η := η) (η' := η') h)

variable (hC : ∀ X : C, IsFinitelyPresentable.{w} X →
  centralizer (C := C) (fun Y => IsFinitelyPresentable.{w} Y) X →
  ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ C), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))

section

variable [(compact C).IsClosedUnderSubobjects]
  [(compact C).IsClosedUnderQuotients]
  [(compact C).ContainsZero]
  [(compact C).IsClosedUnderFiniteProducts]
  [(compact C).IsMonoidal]
  [RigidCategory (CompactObj C)]

include k hC

omit [IsAlgClosed k] [CharZero k] in
/-- The statement of `mem_span_tensorHom_of_compact` on the category of compact objects. -/
theorem mem_span_tensorHom_fullSubcategory {x y x' y' : (CompactObj C)}
    (f : (ofBraided C).obj x.obj ⊗ (ofBraidedInv C).obj y.obj ⟶
      (ofBraided C).obj x'.obj ⊗ (ofBraidedInv C).obj y'.obj) :
    (f.f : x.obj ⊗ y.obj ⟶ x'.obj ⊗ y'.obj) ∈ Submodule.span k
      {h | ∃ (ψ : x.obj ⟶ x'.obj) (ψ' : y.obj ⟶ y'.obj), ψ ⊗ₘ ψ' = h} := by
  have := isFusionCategory_compact k (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := (CompactObj C))
  let g : (ofBraided (CompactObj C)).obj x ⊗ (ofBraidedInv (CompactObj C)).obj y ⟶
      (ofBraided (CompactObj C)).obj x' ⊗ (ofBraidedInv (CompactObj C)).obj y' :=
    { f := ObjectProperty.homMk f.f
      comm := fun U => ObjectProperty.hom_ext _ (f.comm U.obj) }
  let L : (x ⊗ y ⟶ x' ⊗ y') →ₗ[k] (x.obj ⊗ y.obj ⟶ x'.obj ⊗ y'.obj) :=
    { toFun := fun u => u.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := Submodule.mem_map_of_mem (f := L)
    (mem_span_tensorHom k (hasTrivialMuegerCentre_compact hC) g)
  rw [Submodule.map_span] at h
  refine (fun hsub => Submodule.span_mono (R := k)
    (M := x.obj ⊗ y.obj ⟶ x'.obj ⊗ y'.obj) hsub h) ?_
  rintro _ ⟨_, ⟨ψ, ψ', rfl⟩, rfl⟩
  exact ⟨ψ.hom, ψ'.hom, rfl⟩

/-- The statement of `exists_sum_pairs_of_compact` with the rigid category of compact objects. -/
theorem exists_sum_pairs_fullSubcategory (Z : DrinfeldCenter C)
    (hZ : IsFinitelyPresentable.{w} Z.1) :
    ∃ (ι : Type u) (_ : Fintype ι) (x y : ι → C)
      (_ : ∀ j, IsFinitelyPresentable.{w} (x j) ∧ IsFinitelyPresentable.{w} (y j))
      (i : ∀ j, Z ⟶ (ofBraided C).obj (x j) ⊗ (ofBraidedInv C).obj (y j))
      (p : ∀ j, (ofBraided C).obj (x j) ⊗ (ofBraidedInv C).obj (y j) ⟶ Z),
      ∑ j, i j ≫ p j = 𝟙 Z := by
  have := isFusionCategory_compact k (C := C)
  have : Finite (SimpleClass (CompactObj C)) := IsMultifusionCategory.finite_simpleClass (k := k)
  let := Fintype.ofFinite (SimpleClass (CompactObj C))
  let Z' : DrinfeldCenter (CompactObj C) := restrictCompact Z hZ
  obtain ⟨r⟩ := nonempty_retract_sum_pairs k (hasTrivialMuegerCentre_compact hC) Z'
  let F := fun s : SimpleClass (CompactObj C) =>
    (ofBraided (CompactObj C)).obj (Z'.1 ⊗ (s.repᘁ : CompactObj C)) ⊗
      (ofBraidedInv (CompactObj C)).obj s.rep
  refine ⟨SimpleClass (CompactObj C), inferInstance,
    fun s => (Z'.1 ⊗ (s.repᘁ : CompactObj C)).obj, fun s => s.rep.obj,
    fun s => ⟨(Z'.1 ⊗ (s.repᘁ : CompactObj C)).property, s.rep.property⟩,
    fun s => ⟨(r.i ≫ biproduct.π F s).f.hom, comm_of_compact k
      (X := Z) (Y := (ofBraided C).obj ((Z'.1 ⊗ (s.repᘁ : CompactObj C)).obj) ⊗
        (ofBraidedInv C).obj s.rep.obj)
      _ fun U hU =>
      congrArg ((compact C).ι).map ((r.i ≫ biproduct.π F s).comm ⟨U, hU⟩)⟩,
    fun s => ⟨(biproduct.ι F s ≫ r.r).f.hom, comm_of_compact k
      (X := (ofBraided C).obj ((Z'.1 ⊗ (s.repᘁ : CompactObj C)).obj) ⊗
        (ofBraidedInv C).obj s.rep.obj)
      (Y := Z) _ fun U hU =>
      congrArg ((compact C).ι).map ((biproduct.ι F s ≫ r.r).comm ⟨U, hU⟩)⟩, ?_⟩
  have h : ∑ s, (r.i ≫ biproduct.π F s) ≫ biproduct.ι F s ≫ r.r = 𝟙 Z' := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (biproduct.π F _), ← Preadditive.sum_comp]
    exact (congrArg (fun u => r.i ≫ u ≫ r.r)
      (IsBilimit.total (biproduct.isBilimit F))).trans
        ((congrArg (r.i ≫ ·) (Category.id_comp _)).trans r.retract)
  have h' := congrArg ((DrinfeldCenter.forget (CompactObj C) ⋙ (compact C).ι).map) h
  rw [Functor.map_sum] at h'
  apply (DrinfeldCenter.forget C).map_injective
  rw [Functor.map_sum]
  exact h'

/-- The statement of `exists_pairing_of_compact` with the rigid category of compact objects. -/
theorem exists_pairing_fullSubcategory :
    ∃ (I : DrinfeldCenter C) (ε : I.1 ⟶ 𝟙_ C), IsFinitelyPresentable.{w} I.1 ∧
      (∀ m : C, IsFinitelyPresentable.{w} m → Function.Bijective fun f : m ⟶ I.1 =>
        (tensoringLeft C).map f ≫ crossing I ε) ∧
      ∀ Z : DrinfeldCenter C, IsFinitelyPresentable.{w} Z.1 → ∀ φ : Z.1 ⟶ 𝟙_ C,
        ∃! g : Z ⟶ I, g.f ≫ ε = φ := by
  have := isFusionCategory_compact k (C := C)
  have hP := hasTrivialMuegerCentre_compact hC
  have : Finite (SimpleClass (CompactObj C)) := IsMultifusionCategory.finite_simpleClass (k := k)
  let := Fintype.ofFinite (SimpleClass (CompactObj C))
  have : HasFiniteBiproducts (DrinfeldCenter C) := HasFiniteBiproducts.of_hasFiniteProducts
  let F := fun s : SimpleClass (CompactObj C) =>
    (ofBraided C).obj ((s.repᘁ : CompactObj C)).obj ⊗ (ofBraidedInv C).obj s.rep.obj
  let G := pairingSummand ((CompactObj C))
  have hF : IsFinitelyPresentable.{w} (⨁ F).1 := by
    let X : CompactObj C :=
      ⨁ fun s : SimpleClass (CompactObj C) => (s.repᘁ : CompactObj C) ⊗ s.rep
    let q : SimpleClass (CompactObj C) → CompactObj C :=
      fun s => (s.repᘁ : CompactObj C) ⊗ s.rep
    have key : ∀ (W : C) (p : ∀ s, W ⟶ (q s).obj) (i : ∀ s, (q s).obj ⟶ W),
        ∑ s, p s ≫ i s = 𝟙 W → IsFinitelyPresentable.{w} W := fun W p i hpi => by
      refine (compact C).prop_of_retract
        ⟨∑ s, p s ≫ (biproduct.ι q s).hom, ∑ s, (biproduct.π q s).hom ≫ i s, ?_⟩ X.property
      simp only [Preadditive.sum_comp, Category.assoc]
      refine (Finset.sum_congr rfl fun s _ => congrArg (p s ≫ ·) ?_).trans hpi
      rw [Preadditive.comp_sum, Finset.sum_eq_single s (fun t _ ht => by
          rw [← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
            biproduct.ι_π_ne q ht.symm]
          exact zero_comp) (by simp),
        ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, biproduct.ι_π_self]
      exact Category.id_comp _
    have h := congrArg (DrinfeldCenter.forget C).map (IsBilimit.total (biproduct.isBilimit F))
    rw [Functor.map_sum] at h
    exact key _ (fun s => (biproduct.π F s).f) (fun s => (biproduct.ι F s).f) h
  let I' : DrinfeldCenter (CompactObj C) := restrictCompact (⨁ F) hF
  let a : ∀ s, I' ⟶ G s := fun s =>
    { f := ObjectProperty.homMk (biproduct.π F s).f
      comm := fun U => ObjectProperty.hom_ext _ ((biproduct.π F s).comm U.obj) }
  let b : ∀ s, G s ⟶ I' := fun s =>
    { f := ObjectProperty.homMk (biproduct.ι F s).f
      comm := fun U => ObjectProperty.hom_ext _ ((biproduct.ι F s).comm U.obj) }
  let e : I' ≅ pairingObj (CompactObj C) :=
    { hom := biproduct.lift a
      inv := biproduct.desc b
      hom_inv_id := by
        have h : biproduct.lift a ≫ biproduct.desc b = ∑ s, a s ≫ b s := by
          have ht : ∑ s, biproduct.π G s ≫ biproduct.ι G s = 𝟙 (⨁ G) :=
            IsBilimit.total (biproduct.isBilimit G)
          calc _ = biproduct.lift a ≫ 𝟙 (⨁ G) ≫ biproduct.desc b := by simp
            _ = _ := by simp [← ht, Preadditive.sum_comp, Preadditive.comp_sum]
        refine h.trans ?_
        have h' := congrArg (DrinfeldCenter.forget C).map
          (IsBilimit.total (biproduct.isBilimit F))
        rw [Functor.map_sum] at h'
        apply (DrinfeldCenter.forget (CompactObj C) ⋙ (compact C).ι).map_injective
        rw [Functor.map_sum]
        exact h'
      inv_hom_id := biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => by
        refine ((Category.assoc _ _ _).trans ((congrArg (biproduct.ι G s ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (biproduct.lift_π a t)))).trans
          (biproduct.ι_desc_assoc b s (a t)))).trans (Eq.trans ?_
            ((congrArg (· ≫ _) (Category.comp_id _)).symm))
        rcases eq_or_ne s t with rfl | hst
        · rw [biproduct.ι_π_self]
          exact DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _
            (congrArg (fun u => u.f) (biproduct.ι_π_self F s)))
        · rw [biproduct.ι_π_ne G hst]
          exact DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _
            (congrArg (fun u => u.f) (biproduct.ι_π_ne F hst))) }
  let ε : (⨁ F).1 ⟶ 𝟙_ C := (e.hom.f ≫ pairingCounit (CompactObj C)).hom
  have hcr : ∀ (U : CompactObj C) {m : (CompactObj C)} (f : m.obj ⟶ (⨁ F).1),
      f ▷ U.obj ≫ (crossing (⨁ F) ε).app U.obj =
        ((ObjectProperty.homMk f ≫ e.hom.f) ▷ U ≫
          (crossing (pairingObj (CompactObj C)) (pairingCounit (CompactObj C))).app U).hom := by
    intro U m f
    rw [crossing_app, crossing_app, comp_whiskerRight, Category.assoc, reassoc_of% (e.hom.comm U),
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  refine ⟨⨁ F, ε, hF, fun m hm => ⟨fun f g h => ?_, fun η => ?_⟩, fun Z hZ φ => ?_⟩
  · have h' : (ObjectProperty.homMk f ≫ e.hom.f : (⟨m, hm⟩ : CompactObj C) ⟶ _) =
        ObjectProperty.homMk g ≫ e.hom.f :=
      (bijective_crossing_pairingCounit k hP
        (fun _ i _ => isSplitMono_of_charZero k i) (⟨m, hm⟩ : CompactObj C)).1 <| NatTrans.ext <|
        funext fun U =>
        ObjectProperty.hom_ext _ (by
          have hU : f ▷ U.obj ≫ (crossing (⨁ F) ε).app U.obj =
              g ▷ U.obj ≫ (crossing (⨁ F) ε).app U.obj :=
            congrArg (fun u : tensorLeft m ⟶ 𝟭 C => u.app U.obj) h
          exact (hcr U (m := ⟨m, hm⟩) f).symm.trans (hU.trans (hcr U (m := ⟨m, hm⟩) g)))
    have h'' := congrArg (· ≫ e.inv.f) h'
    simp only [Category.assoc, ← comp_f, e.hom_inv_id] at h''
    exact congrArg ((compact C).ι).map
      ((Category.comp_id _).symm.trans (h''.trans (Category.comp_id _)))
  · obtain ⟨g, hg⟩ := (bijective_crossing_pairingCounit k hP
        (fun _ i _ => isSplitMono_of_charZero k i) (⟨m, hm⟩ : CompactObj C)).2
      { app := fun U => ObjectProperty.homMk (η.app U.obj)
        naturality := fun U V q => ObjectProperty.hom_ext _ (η.naturality q.hom) }
    have := IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k) m
    refine ⟨(g ≫ e.inv.f).hom, IsIndFiniteSemisimple.natTrans_ext_compact k fun U hU => ?_⟩
    refine (hcr ⟨U, hU⟩ (m := ⟨m, hm⟩) (g ≫ e.inv.f).hom).trans ?_
    have hg' : (ObjectProperty.homMk (g ≫ e.inv.f).hom ≫ e.hom.f) = g := by
      change (g ≫ e.inv.f) ≫ e.hom.f = g
      rw [Category.assoc, ← comp_f, e.inv_hom_id]
      exact Category.comp_id g
    rw [hg']
    exact congrArg ((compact C).ι).map
      (congrArg
        (fun u : tensorLeft (⟨m, hm⟩ : CompactObj C) ⟶ 𝟭 (CompactObj C) => u.app ⟨U, hU⟩) hg)
  · obtain ⟨g, hg, hu⟩ := existsUnique_comp_pairingCounit k hP (restrictCompact Z hZ)
      (ObjectProperty.homMk φ)
    have hge : (g ≫ e.inv).f ≫ e.hom.f = g.f := by
      rw [← comp_f, Category.assoc, e.inv_hom_id, Category.comp_id]
    refine ⟨⟨(g ≫ e.inv).f.hom, comm_of_compact k _ fun U hU =>
      congrArg ((compact C).ι).map ((g ≫ e.inv).comm ⟨U, hU⟩)⟩, ?_, fun g' hg' => ?_⟩
    · exact congrArg ((compact C).ι).map
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hge).trans hg))
    · let g₁ : restrictCompact Z hZ ⟶ I' :=
        { f := ObjectProperty.homMk g'.f
          comm := fun U => ObjectProperty.hom_ext _ (g'.comm U.obj) }
      have h := hu (g₁ ≫ e.hom) (ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans hg'))
      refine DrinfeldCenter.hom_ext ?_
      exact congrArg (DrinfeldCenter.forget (CompactObj C) ⋙ (compact C).ι).map
        ((Iso.eq_comp_inv e).2 h : g₁ = g ≫ e.inv)

end

include k hC

omit [IsAlgClosed k] [CharZero k] in
/-- A morphism of the centre between products of compact objects crossed by the braiding and by
the inverse braiding is a sum of products of morphisms. -/
theorem mem_span_tensorHom_of_compact {x y x' y' : C} (hx : IsFinitelyPresentable.{w} x)
    (hy : IsFinitelyPresentable.{w} y) (hx' : IsFinitelyPresentable.{w} x')
    (hy' : IsFinitelyPresentable.{w} y')
    (f : (ofBraided C).obj x ⊗ (ofBraidedInv C).obj y ⟶
      (ofBraided C).obj x' ⊗ (ofBraidedInv C).obj y') :
    (f.f : x ⊗ y ⟶ x' ⊗ y') ∈
      Submodule.span k {h | ∃ (ψ : x ⟶ x') (ψ' : y ⟶ y'), ψ ⊗ₘ ψ' = h} := by
  have : (compact C).IsClosedUnderSubobjects :=
    IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : (compact C).IsClosedUnderQuotients :=
    IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : (compact C).ContainsZero := IsIndFiniteSemisimple.containsZero_compact
  have : (compact C).IsClosedUnderFiniteProducts :=
    IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : (compact C).IsMonoidal := IsIndMultifusionCategory.isMonoidal_compact k
  obtain ⟨_⟩ := IsIndMultifusionCategory.nonempty_rigidCategory_compact k (C := C)
  exact mem_span_tensorHom_fullSubcategory k hC (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩)
    (y' := ⟨y', hy'⟩) f

/-- An object of the centre with a compact carrier is a direct summand of a finite sum of products
of compact objects crossed by the braiding and by the inverse braiding. -/
theorem exists_sum_pairs_of_compact (Z : DrinfeldCenter C) (hZ : IsFinitelyPresentable.{w} Z.1) :
    ∃ (ι : Type u) (_ : Fintype ι) (x y : ι → C)
      (_ : ∀ j, IsFinitelyPresentable.{w} (x j) ∧ IsFinitelyPresentable.{w} (y j))
      (i : ∀ j, Z ⟶ (ofBraided C).obj (x j) ⊗ (ofBraidedInv C).obj (y j))
      (p : ∀ j, (ofBraided C).obj (x j) ⊗ (ofBraidedInv C).obj (y j) ⟶ Z),
      ∑ j, i j ≫ p j = 𝟙 Z := by
  have : (compact C).IsClosedUnderSubobjects :=
    IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : (compact C).IsClosedUnderQuotients :=
    IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : (compact C).ContainsZero := IsIndFiniteSemisimple.containsZero_compact
  have : (compact C).IsClosedUnderFiniteProducts :=
    IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : (compact C).IsMonoidal := IsIndMultifusionCategory.isMonoidal_compact k
  obtain ⟨_⟩ := IsIndMultifusionCategory.nonempty_rigidCategory_compact k (C := C)
  exact exists_sum_pairs_fullSubcategory k hC Z hZ

/-- Some object `I` of the centre with compact carrier and a morphism `ε : I ⟶ 𝟙` of the category
pair compact objects with transformations to the identity functor, and represent morphisms to the
unit among objects of the centre with compact carrier. -/
theorem exists_pairing_of_compact :
    ∃ (I : DrinfeldCenter C) (ε : I.1 ⟶ 𝟙_ C), IsFinitelyPresentable.{w} I.1 ∧
      (∀ m : C, IsFinitelyPresentable.{w} m → Function.Bijective fun f : m ⟶ I.1 =>
        (tensoringLeft C).map f ≫ crossing I ε) ∧
      ∀ Z : DrinfeldCenter C, IsFinitelyPresentable.{w} Z.1 → ∀ φ : Z.1 ⟶ 𝟙_ C,
        ∃! g : Z ⟶ I, g.f ≫ ε = φ := by
  have : (compact C).IsClosedUnderSubobjects :=
    IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : (compact C).IsClosedUnderQuotients :=
    IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : (compact C).ContainsZero := IsIndFiniteSemisimple.containsZero_compact
  have : (compact C).IsClosedUnderFiniteProducts :=
    IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : (compact C).IsMonoidal := IsIndMultifusionCategory.isMonoidal_compact k
  obtain ⟨_⟩ := IsIndMultifusionCategory.nonempty_rigidCategory_compact k (C := C)
  exact exists_pairing_fullSubcategory k hC

end IsIndFusionCategory

end Canon
