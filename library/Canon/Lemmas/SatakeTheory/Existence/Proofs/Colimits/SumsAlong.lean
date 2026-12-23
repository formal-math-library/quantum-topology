import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.Proofs.InvertibleLegs
import Canon.Lemmas.SatakeTheory.Existence.FiberSums

/-!
# Sums along an arrow

Maps out of an object of a fibre over an arrow of the base are maps out of its transport.  So a
family of morphisms of a fibre is a sum along the arrow when its transports are a coproduct, which
may be tested on a cocone of a discrete diagram.

## Main definitions and results

* `SatakeTheory.IsSumAlong P f i`: maps out of an object over `f` are families of maps.
* `SatakeTheory.isSumAlong_iff_transport`
* `SatakeTheory.exists_discreteCocone`
-/

universe u

open CategoryTheory Functor Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

namespace SatakeTheory

section Category

variable {𝒳 𝒮 A B : Type*} [Category* 𝒳] [Category* 𝒮] [Category* A] [Category* B] {P : 𝒳 ⥤ 𝒮}
  {R S : 𝒮} {f : R ⟶ S} {Λ : Type*}

variable (P f) in
/-- Maps out of an object over an arrow of the base are families of maps out of other objects. -/
def IsSumAlong {F : Λ → 𝒳} {x : 𝒳} (i : ∀ l, F l ⟶ x) : Prop :=
  ∀ ⦃D : 𝒳⦄, P.obj D = S → ∀ φ : ∀ l, F l ⟶ D, (∀ l, P.IsHomLift f (φ l)) →
    ∃! ψ : x ⟶ D, P.IsHomLift f ψ ∧ ∀ l, i l ≫ ψ = φ l

/-- Sums along an identity are coproducts of the objects over one object. -/
theorem isSumAlong_id_iff {F : Λ → 𝒳} {x : 𝒳} {i : ∀ l, F l ⟶ x} :
    IsSumAlong P (𝟙 S) i ↔ IsFiberSum P S i :=
  Iff.rfl

/-- **Sums along an arrow are sums after transport.** -/
theorem isSumAlong_iff_transport {ιA : A ⥤ 𝒳} {ιB : B ⥤ 𝒳} (hB : P.IsFibreModel S ιB) {G : A ⥤ B}
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, P.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m)) {F : Λ → A}
    {x : A} (i : ∀ l, F l ⟶ x) : IsSumAlong P f (fun l => ιA.map (i l)) ↔
      ∀ ⦃z : B⦄ (φ : ∀ l, G.obj (F l) ⟶ z), ∃! ψ : G.obj x ⟶ z, ∀ l, G.map (i l) ≫ ψ = φ l := by
  have hid : ∀ {y : A} {z : B} (m : G.obj y ⟶ z), P.IsHomLift f (τ y ≫ ιB.map m) :=
    fun {y z} m => by
      have := hB.isHomLift m
      simpa using (inferInstance : P.IsHomLift (f ≫ 𝟙 S) (τ y ≫ ιB.map m))
  have hinj : ∀ {y : A} {z : B} {m m' : G.obj y ⟶ z}, τ y ≫ ιB.map m = τ y ≫ ιB.map m' → m = m' :=
    fun {y z m m'} h => by
      have := hB.isHomLift m
      have := hB.isHomLift m'
      exact hB.map_injective (IsStronglyCocartesian.ext P f (τ y) (𝟙 S) h)
  have hex : ∀ {y : A} {z : B} (ψ : ιA.obj y ⟶ ιB.obj z), P.IsHomLift f ψ →
      ∃ m, τ y ≫ ιB.map m = ψ := fun {y z} ψ hψ => by
    obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ := IsStronglyCocartesian.universal_property P f (τ y) (𝟙 S) f
      (Category.comp_id f).symm ψ
    obtain ⟨m, rfl⟩ := hB.exists_map_eq χ hχ
    exact ⟨m, rfl⟩
  have hc : ∀ {z : B} (ψ : G.obj x ⟶ z) (φ : ∀ l, G.obj (F l) ⟶ z),
      (∀ l, ιA.map (i l) ≫ τ x ≫ ιB.map ψ = τ (F l) ≫ ιB.map (φ l)) ↔
        ∀ l, G.map (i l) ≫ ψ = φ l := fun {z} ψ φ => forall_congr' fun l => by
    rw [← Category.assoc, hnat, Category.assoc, ← ιB.map_comp]
    exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
  refine ⟨fun h z φ => ?_, fun h D hD φ hφ => ?_⟩
  · have := hB.isHomLift (𝟙 z)
    obtain ⟨ψ, ⟨hψ, hψi⟩, hu⟩ := h (IsHomLift.codomain_eq P (𝟙 S) (ιB.map (𝟙 z)))
      (fun l => τ (F l) ≫ ιB.map (φ l)) fun l => hid (φ l)
    obtain ⟨m, rfl⟩ := hex ψ hψ
    exact ⟨m, (hc m φ).1 hψi, fun m' hm' => hinj (hu _ ⟨hid m', (hc m' φ).2 hm'⟩)⟩
  · obtain ⟨z, rfl⟩ := hB.exists_obj_eq D hD
    choose φ' hφ' using fun l => hex (φ l) (hφ l)
    obtain rfl : (fun l => τ (F l) ≫ ιB.map (φ' l)) = φ := funext hφ'
    obtain ⟨m, hm, hu⟩ := h φ'
    refine ⟨τ x ≫ ιB.map m, ⟨hid m, (hc m φ').2 hm⟩, fun ψ ⟨hψ, hψi⟩ => ?_⟩
    obtain ⟨m', rfl⟩ := hex ψ hψ
    rw [hu m' ((hc m' φ').1 hψi)]

/-- A morphism of a fibre is invertible after transport when it keeps the universal arrow. -/
theorem isIso_transport {ιA : A ⥤ 𝒳} {ιB : B ⥤ 𝒳} (hB : P.IsFibreModel S ιB) {G : A ⥤ B}
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, P.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m)) {y x : A}
    (i : y ⟶ x) {M : 𝒳} {m : ιA.obj x ⟶ M} (hm : P.IsStronglyCocartesian f m)
    (hi : P.IsStronglyCocartesian f (ιA.map i ≫ m)) : IsIso (G.map i) := by
  have := hτ x
  have := hB.isHomLift (G.map i)
  obtain ⟨c, hc, hmc⟩ := exists_iso_of_isStronglyCocartesian (π := P) (f := f) m (τ x)
  have h₁ : P.IsStronglyCocartesian (f ≫ 𝟙 S) (τ y ≫ ιB.map (G.map i)) := by
    have := IsStronglyCocartesian.of_isIso P (𝟙 S) c.hom
    rw [← hnat, ← hmc, ← Category.assoc]
    infer_instance
  have := IsStronglyCocartesian.of_comp P (f := f) (g := 𝟙 S) (φ := τ y) (ψ := ιB.map (G.map i))
  have : IsIso (ιB.map (G.map i)) :=
    IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 S) (ιB.map (G.map i))
  have : P.IsHomLift (𝟙 S) (asIso (ιB.map (G.map i))).hom := hB.isHomLift (G.map i)
  obtain ⟨n, hn⟩ := hB.exists_map_eq _ (IsHomLift.lift_id_inv P S (asIso (ιB.map (G.map i))))
  exact ⟨n, hB.map_injective (by rw [ιB.map_comp, hn, asIso_inv, IsIso.hom_inv_id, ιB.map_id]),
    hB.map_injective (by rw [ιB.map_comp, hn, asIso_inv, IsIso.inv_hom_id, ιB.map_id])⟩

/-- Sums over an object are sums along universal arrows to it. -/
theorem IsSumAlong.of_isStronglyCocartesian {E F : Λ → 𝒳} {K x : 𝒳} {κ : ∀ l, E l ⟶ K}
    (h : IsSumAlong P (𝟙 S) κ) (hκ : ∀ l, P.IsHomLift (𝟙 S) (κ l)) {k : x ⟶ K}
    (hk : P.IsStronglyCocartesian f k) {e : ∀ l, F l ⟶ E l}
    (he : ∀ l, P.IsStronglyCocartesian f (e l)) {i : ∀ l, F l ⟶ x}
    (hi : ∀ l, i l ≫ k = e l ≫ κ l) : IsSumAlong P f i := by
  intro D hD φ hφ
  have hf : f = f ≫ 𝟙 S := (Category.comp_id f).symm
  choose χ hχ _ using fun l => IsStronglyCocartesian.universal_property P f (e l) (𝟙 S) f hf (φ l)
  obtain ⟨ψ, ⟨hψ, hψκ⟩, hu⟩ := h hD χ fun l => (hχ l).1
  refine ⟨k ≫ ψ, ⟨?_, fun l => ?_⟩, fun ψ' ⟨hψ', hψi⟩ => ?_⟩
  · simpa using (inferInstance : P.IsHomLift (f ≫ 𝟙 S) (k ≫ ψ))
  · rw [← Category.assoc, hi, Category.assoc, hψκ, (hχ l).2]
  · obtain ⟨ξ, ⟨hξ, rfl⟩, -⟩ := IsStronglyCocartesian.universal_property P f k (𝟙 S) f hf ψ'
    refine congrArg (k ≫ ·) (hu ξ ⟨hξ, fun l => ?_⟩)
    have := hκ l
    have := (hχ l).1
    have : P.IsHomLift (𝟙 S) (κ l ≫ ξ) := by
      simpa using (inferInstance : P.IsHomLift (𝟙 S ≫ 𝟙 S) (κ l ≫ ξ))
    refine IsStronglyCocartesian.ext P f (e l) (𝟙 S) ?_
    rw [(hχ l).2, ← Category.assoc, ← hi, Category.assoc, hψi]

/-- Sums along an arrow may be reindexed. -/
theorem isSumAlong_comp_equiv {J : Type*} (σ : J ≃ Λ) {F : Λ → 𝒳} {x : 𝒳} {i : ∀ l, F l ⟶ x} :
    IsSumAlong P f (fun j => i (σ j)) ↔ IsSumAlong P f i := by
  refine ⟨fun h D hD φ hφ => ?_, fun h D hD φ hφ => ?_⟩
  · exact (existsUnique_congr fun ψ => and_congr_right' σ.surjective.forall).2
      (h hD (fun j => φ (σ j)) fun j => hφ (σ j))
  · let φ' := Equiv.piCongrLeft (fun l => F l ⟶ D) σ φ
    have e : ∀ j, φ' (σ j) = φ j := Equiv.piCongrLeft_apply_apply (fun l => F l ⟶ D) σ φ
    refine (existsUnique_congr fun ψ => and_congr_right' ?_).1
      (h hD φ' (σ.surjective.forall.2 fun j => (e j).symm ▸ hφ j))
    exact σ.surjective.forall.trans (forall_congr' fun j => by rw [e])

end Category

section Cocone

open DiscreteDiagram

variable {C E : SSet.{u}} [Quasicategory C] [Quasicategory E] {J : Type u}

/-- **Colimits of discrete diagrams are coproducts** in the homotopy category, where they exist. -/
theorem isColimitCocone_discrete_iff (hE : HasColimitsOfShape (sset J) E) {c : sset J ⊗ Δ[1] ⟶ E}
    {z : E _⦋0⦌} (hc : ι₁ ≫ c = SSet.const z) {y : J → E _⦋0⦌} (hy : ∀ j, (ι₀ ≫ c).app _ j = y j)
    (hz : ∀ j, (ι₁ ≫ c).app _ j = z) : InfinityCat.IsColimitCocone c z ↔
      ∀ ⦃w⦄ (φ : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj E) (y j) ⟶ w),
        ∃! ψ : HomotopyCategory.mk z ⟶ w, ∀ j,
          HomotopyCategory.homMk (edgeAt c j (hy j) (hz j)).toTruncated ≫ ψ = φ j := by
  obtain rfl : (fun j => (ι₀ ≫ c).app _ j) = y := funext hy
  refine ⟨fun h w φ => ?_, fun h => ?_⟩
  · obtain ⟨L⟩ := nonempty_isColimit_cofan h
    exact ⟨L.desc (Cofan.mk w φ), fun j => L.fac (Cofan.mk w φ) ⟨j⟩, fun ψ hψ =>
      L.hom_ext fun ⟨j⟩ => (hψ j).trans (L.fac (Cofan.mk w φ) ⟨j⟩).symm⟩
  · obtain ⟨h', z', h₀, hh⟩ := hE (ι₀ ≫ c)
    have key : ∀ {y' : J → E _⦋0⦌} (hy' : ∀ j, (ι₀ ≫ c).app _ j = y' j), Nonempty (IsColimit
        (Cofan.mk (HomotopyCategory.mk (V := (truncation 2).obj E) z) fun j : (sset J) _⦋0⦌ =>
          HomotopyCategory.homMk (edgeAt c j (hy' j) (hz j)).toTruncated)) := fun {y'} hy' => by
      obtain rfl : (fun j => (ι₀ ≫ c).app _ j) = y' := funext hy'
      exact ⟨Cofan.IsColimit.mk _ (fun t => (h t.inj).choose) (fun t => (h t.inj).choose_spec.1)
        fun t => (h t.inj).choose_spec.2⟩
    obtain ⟨L⟩ := key (y' := fun j => (ι₀ ≫ h').app _ j) fun j => by rw [h₀]
    exact isColimitCocone_of_isColimit_cofan hh h₀.symm hc L

/-- **A family of morphisms of the homotopy category is a cocone on a discrete diagram**, a colimit
cocone after a functor when its images are a coproduct. -/
theorem exists_discreteCocone {x : J → C _⦋0⦌} {s : C _⦋0⦌}
    (m : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj C) (x j) ⟶ HomotopyCategory.mk s) :
    ∃ D : sset J ⊗ Δ[1] ⟶ C, ι₁ ≫ D = SSet.const s ∧ ∀ {E : SSet.{u}} [Quasicategory E] (T : C ⟶ E),
      ((∀ j, IsIso ((mapHomotopyCategory ((truncation 2).map T)).map (m j))) →
        HasInvertibleLegs (D ≫ T)) ∧ (HasColimitsOfShape (sset J) E →
          (InfinityCat.IsColimitCocone (D ≫ T) (T.app _ s) ↔
            ∀ ⦃z⦄ (φ : ∀ j, (mapHomotopyCategory ((truncation 2).map T)).obj (.mk (x j)) ⟶ z),
              ∃! ψ : (mapHomotopyCategory ((truncation 2).map T)).obj (.mk s) ⟶ z,
                ∀ j, (mapHomotopyCategory ((truncation 2).map T)).map (m j) ≫ ψ = φ j)) := by
  choose e he using fun j => TwoCells.exists_homMk_eq (m j)
  obtain rfl : (fun j => HomotopyCategory.homMk (e j).toTruncated) = m := funext he
  obtain ⟨D, h₀, h₁, hD⟩ := exists_homotopy (p := hom x) (q := SSet.const s) fun j =>
    Edge.mk (e j).edge ((e j).src_eq.trans (hom_app_zero x j).symm)
      ((e j).tgt_eq.trans (SSet.const_app_vertex _ _).symm)
  have hx : ∀ j, (ι₀ ≫ D).app _ j = x j := fun j => by rw [h₀, hom_app_zero]
  have hs : ∀ j, (ι₁ ≫ D).app _ j = s := fun j => by rw [h₁, SSet.const_app_vertex]
  have hj : ∀ j, SSet.yonedaEquiv (lift (SSet.const (show (sset J) _⦋0⦌ from j)) (𝟙 Δ[1]) ≫ D) =
    (e j).edge := fun j => congrArg Edge.edge (hD j)
  refine ⟨D, h₁, fun {E} _ T => ?_⟩
  have hT : ∀ j, edgeAt (D ≫ T) j (a := T.app _ (x j)) (b := T.app _ s) (congrArg (T.app _) (hx j))
      (congrArg (T.app _) (hs j)) = (e j).map T := fun j => SSet.Edge.ext (by
    change SSet.yonedaEquiv (lift (SSet.const (show (sset J) _⦋0⦌ from j)) (𝟙 Δ[1]) ≫ D ≫ T) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hj]
    rfl)
  refine ⟨fun h j => ?_, fun hE => ?_⟩
  · have hi : IsIso (HomotopyCategory.homMk ((e j).map T).toTruncated) :=
      (mapHomotopyCategory_homMk _ (e j).toTruncated) ▸ h j
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hi
    exact ⟨I.ofEq (congrArg Edge.edge (hT j)).symm⟩
  · refine (isColimitCocone_discrete_iff hE (ι₁_comp_comp_eq_const T h₁)
      (fun j => congrArg (T.app _) (hx j)) fun j => congrArg (T.app _) (hs j)).trans ?_
    refine forall_congr' fun z => forall_congr' fun φ => existsUnique_congr fun ψ =>
      forall_congr' fun j => Eq.congr_left (congrArg (· ≫ ψ) ?_)
    rw [hT]
    exact (mapHomotopyCategory_homMk _ _).symm

end Cocone

section Fibration

variable {O : Type u} [Category.{0} O] {A : SSet.{u}} {p : A ⟶ nerve O} [InnerFibration p]
  {R S S₀ : O} {I : Type*} {T : I → O} {f : R ⟶ S} (t : Transport p f) {f₀ : R ⟶ S₀}
  (t₀ : Transport p f₀) {g : ∀ a, R ⟶ T a} (tg : ∀ a, Transport p (g a)) {J : Type u}

/-- **Sums along an arrow from sums along another.**  Let transport along `f` take a colimit of
discrete diagrams along `f₀` that is constant along other arrows to a colimit.  Then a sum along
`f₀` that is constant along the others is a sum along `f`. -/
theorem isSumAlong_of_transport
    (h : ∀ (D : DiscreteDiagram.sset J ⊗ Δ[1] ⟶ (fibreQCat p R).obj) d, ι₁ ≫ D = SSet.const d →
      InfinityCat.IsColimitCocone (D ≫ t₀.functor.hom) (t₀.functor.hom.app _ d) →
        (∀ a, HasInvertibleLegs (D ≫ (tg a).functor.hom)) →
          InfinityCat.IsColimitCocone (D ≫ t.functor.hom) (t.functor.hom.app _ d))
    (hS : HasColimitsOfShape (DiscreteDiagram.sset J) (fibreQCat p S).obj)
    (hS₀ : HasColimitsOfShape (DiscreteDiagram.sset J) (fibreQCat p S₀).obj)
    {F : J → ((truncation 2).obj A).HomotopyCategory} {x : ((truncation 2).obj A).HomotopyCategory}
    (hx : (indexFunctor p).obj x = R) {i : ∀ j, F j ⟶ x}
    (hi : ∀ j, (indexFunctor p).IsHomLift (𝟙 R) (i j)) (h₀ : IsSumAlong (indexFunctor p) f₀ i)
    (hg : ∀ a, ∃ (M : _) (m : x ⟶ M), (indexFunctor p).IsStronglyCocartesian (g a) m ∧
      ∀ j, (indexFunctor p).IsStronglyCocartesian (g a) (i j ≫ m)) :
    IsSumAlong (indexFunctor p) f i := by
  have : ∀ X, Quasicategory (fibreQCat p X).obj := fun X => (fibreQCat p X).property
  obtain ⟨s, rfl⟩ := exists_fibre_vertex_mk x hx
  choose y hy using fun j =>
    exists_fibre_vertex_mk (F j) (IsHomLift.domain_eq (indexFunctor p) (𝟙 R) (i j))
  obtain rfl : F = fun j => HomotopyCategory.mk (y j).1 := funext hy
  choose m hm using fun j => exists_fibreHo_map_eq (p := p) (x := y j) (y := s) (i j)
  obtain rfl : (fun j => (fibreHo p R).map (m j)) = i := funext hm
  obtain ⟨D, hD, hT⟩ := exists_discreteCocone m
  refine (isSumAlong_iff_transport (isFibreModel_fibreHo (p := p) S) t.arrowAt
    t.isStronglyCocartesian_arrowAt t.map_comp_arrowAt m).2
      (((hT t.functor.hom).2 hS).1 (h D s hD ?_ fun a => ?_))
  · exact ((hT t₀.functor.hom).2 hS₀).2 ((isSumAlong_iff_transport
      (isFibreModel_fibreHo (p := p) S₀) t₀.arrowAt t₀.isStronglyCocartesian_arrowAt
        t₀.map_comp_arrowAt m).1 h₀)
  · obtain ⟨M, n, hn, hmn⟩ := hg a
    exact (hT (tg a).functor.hom).1 fun j => isIso_transport (isFibreModel_fibreHo (p := p) (T a))
      (tg a).arrowAt (tg a).isStronglyCocartesian_arrowAt (tg a).map_comp_arrowAt (m j) hn (hmn j)

end Fibration

end SatakeTheory
